/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ThreeSum.ChanHe.PreprocessingEntries
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.Decision.VisitorLoop
import CslibFrontier.Algorithms.WordRAM.ThreeSum.ChanHe.PreprocessingLoad
import CslibFrontier.Algorithms.WordRAM.ThreeSum.ChanHe.PreprocessingSetup
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.GhostLoop
import CslibFrontier.Computability.WordRAM.Sequence

/-!
# Native frontend-forest initialization and execution with in-place node consumption

The six native envelope-preparation instructions initialize the exponentiation loop from the
actual saved input length. The shared snapshot, prime-table builder and layout programs prepare
the physical regions before the first root.

The outer proof state records completed root descriptors and the nodes already consumed. Each
actual iteration loads the next native frontend descriptor, executes its complete root visitor
and increments the real descriptor index. Root-local allocation ceilings preserve space for every
later root. Solver work is charged once for each actual mathematical node, including its order
and multiplicity; skipped native descriptors carry traversal charges only.

## Main definitions

* `rootArena`: restricts one root to its allocation allowance without moving physical regions.
* `ForestCursor`, `ForestCursor.Invariant`, `ForestCursor.credit`: outer forest proof state.

## Main results

* `exec_prepareEnvelope`, `exec_initializeEnvelope`: charged value-envelope initialization.
* `initialize_forest`: shared preparation and envelope loop establishing the initial invariant.
* `execute_next_root`, `forest_body_exec`, `forest_exec`: complete native forest execution.

These native composition and frame proofs are original; the power loop is reused unchanged.
-/

public section

section

namespace Cslib.Algorithms.WordRAM.ThreeSum.Decision.Visitor

open Cslib.WordRAM

/-- Prepare the actual native power-loop registers without publishing any traversal metadata. -/
theorem exec_prepareEnvelope {r κ n w : ℕ} (x : Data (registerCount r))
    (hn : x.regs (controllerRegisters r inputLength) = n)
    (hB : Fits w (n + 2)) (hE : Fits w (envelopeExponent κ)) :
    ∃ y, ExecWithin w (prepareEnvelope κ) x y 6 ∧
      y.regs (controllerRegisters r scale) = n + 2 ∧
      y.regs (controllerRegisters r envelope) = 1 ∧
      y.regs (controllerRegisters r remaining) = envelopeExponent κ ∧
      y.regs (controllerRegisters r one) = 1 ∧
      y.regs (controllerRegisters r zero) = 0 ∧
      y.regs (controllerRegisters r answer) = x.regs (controllerRegisters r answer) ∧
      (∀ i, y.regs (preprocessingRegisters r i) = x.regs (preprocessingRegisters r i)) ∧
      y.mem = x.mem := by
  have hne {i j : Fin 16} : controllerRegisters r i = controllerRegisters r j ↔ i = j :=
    (controller_injective r).eq_iff
  have hp (i : Fin 128) (j : Fin 16) : preprocessingRegisters r i ≠ controllerRegisters r j :=
    (controller_ne_preprocessing j i).symm
  wram_exec (disch := (
    (try simp +decide only [Data.set_regs, Function.update_apply, hne, hn, ↓reduceIte])
    fits)) [prepareEnvelope]
  simp +decide [Data.set_regs, Data.set_mem, hne, hp, hn]

/-- Compute the actual envelope at the same uniform width used by every native node call. -/
theorem exec_initializeEnvelope {r κ n w d : ℕ} (x : Data (registerCount r))
    (hw : width κ d n ≤ w)
    (hn : x.regs (controllerRegisters r inputLength) = n) :
    ∃ y, ExecWithin w (.seq (prepareEnvelope κ) (power.rename (controllerRegisters r))) x y
        (4 * envelopeExponent κ + 8) ∧
      y.regs (controllerRegisters r envelope) = (n + 2) ^ envelopeExponent κ ∧
      y.regs (controllerRegisters r one) = 1 ∧
      y.regs (controllerRegisters r answer) = x.regs (controllerRegisters r answer) ∧
      (∀ i, y.regs (preprocessingRegisters r i) = x.regs (preprocessingRegisters r i)) ∧
      y.mem = x.mem := by
  obtain ⟨hV, hE, hB, _⟩ := envelope_fits hw
  obtain ⟨a, ha, has, hav, har, hao, haz, haa, hap, ham⟩ :=
    exec_prepareEnvelope x hn hB hE
  obtain ⟨y, hb, ⟨hbV, _, hbr, hbm⟩, hframe⟩ :=
    ExecWithin.rename_post (controller_injective r) (exec_power (a.comap (controllerRegisters r))
      (by omega : 1 ≤ n + 2) has har hav hao haz hV hE)
  refine ⟨y, (ha.seq hb).mono (by omega), hbV, ?_, ?_, ?_, hbm.trans ham⟩
  · exact (hbr _ (by decide) (by decide)).trans hao
  · exact (hbr _ (by decide) (by decide)).trans haa
  · intro i
    exact (hframe _ (fun j => controller_ne_preprocessing j i)).trans (hap i)

end Cslib.Algorithms.WordRAM.ThreeSum.Decision.Visitor

end

section

namespace Cslib.Algorithms.WordRAM.ThreeSum.Decision.Visitor

open Cslib.WordRAM
open Cslib.Algorithms.ThreeSum.ChanHe (Node)
open ChanHe.Traversal

/-- Restrict one root to its allocation allowance without moving any physical region. -/
@[expose] def rootArena {r : ℕ} (a : Arena) (x : Data (registerCount r)) : Arena :=
  { a with ceiling := x.regs (preprocessingRegisters r heap) +
    Math.work a.fuel * allocationSize a.n a.m a.N }

/-- A smaller root allocation allowance retains the admitted native kernel envelope. -/
theorem rootArena_ready {r w : ℕ} {a : Arena} {x : Data (registerCount r)}
    (hw : a.Ready w) (hh : (rootArena a x).ceiling ≤ a.ceiling) :
    (rootArena a x).Ready w := by
  refine ⟨hw.1, hw.2.1, ?_⟩
  apply GenericRAM.Signed.Fits.of_natAbs_le hw.2.2
  simp only [Int.natAbs_natCast]
  dsimp only [envelope, rootArena] at *
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4)

/-- The caller's same value and address envelope covers every restricted root. -/
theorem rootArena_resources {r κ n : ℕ} {a : Arena} {x : Data (registerCount r)}
    (hh : (rootArena a x).ceiling ≤ a.ceiling)
    (h : a.ceiling ≤ (n + 2) ^ envelopeExponent κ ∧
      4 * a.N < (n + 2) ^ envelopeExponent κ ∧
      60 * a.U + 40 ≤ (n + 2) ^ envelopeExponent κ) :
    (rootArena a x).ceiling ≤ (n + 2) ^ envelopeExponent κ ∧
      4 * (rootArena a x).N < (n + 2) ^ envelopeExponent κ ∧
      60 * (rootArena a x).U + 40 ≤ (n + 2) ^ envelopeExponent κ :=
  ⟨hh.trans h.1, h.2⟩

/-- Proof state of the actual descriptor loop. -/
structure ForestCursor where
  /-- Number of actual root descriptors already consumed. -/
  index : ℕ
  /-- Exact ordered mathematical nodes already supplied to the native solver. -/
  nodes : List Node

/-- Exact pending mathematical preorder for the untouched frontend descriptors. -/
@[expose] def ForestCursor.remaining (s : ForestCursor) (a : Arena)
    (l : Frontend.Layout) (U : ℕ) (rs : List (ℕ × ℕ)) : List Node :=
  Math.output (Nat.primesLE a.m) a.Λ
    (((ChanHe.Preprocessing.entries l U rs).drop s.index).map Entry.task)

/-- Outer traversal credit plus charges for the actual nodes still awaiting the solver. -/
@[expose] def ForestCursor.credit (s : ForestCursor) (a : Arena)
    (l : Frontend.Layout) (U : ℕ) (rs : List (ℕ × ℕ)) (T : ℕ) : ℕ :=
  (l.count - s.index) * (rootTime a.fuel a.n a.m a.N + 17) +
    (s.remaining a l U rs).length * T

/-- Loading the next descriptor consumes precisely its recursion preorder before later roots. -/
theorem ForestCursor.remaining_step {a : Arena} {l : Frontend.Layout} {U : ℕ}
    {rs : List (ℕ × ℕ)} (s : ForestCursor) (nodes : List Node)
    (hi : s.index < l.count)
    (hf : a.fuel = Cslib.Algorithms.ThreeSum.ChanHe.fuel l.n) :
    s.remaining a l U rs =
      (ChanHe.Preprocessing.entry l U a.fuel rs s.index).task.output
        (Nat.primesLE a.m) a.Λ ++
      (ForestCursor.mk (s.index + 1) nodes).remaining a l U rs := by
  have hlen : s.index < (ChanHe.Preprocessing.entries l U rs).length := by
    simpa only [ChanHe.Preprocessing.entries, List.length_map, List.length_range] using hi
  have hdrop : (ChanHe.Preprocessing.entries l U rs).drop s.index =
      ChanHe.Preprocessing.entry l U a.fuel rs s.index ::
        (ChanHe.Preprocessing.entries l U rs).drop (s.index + 1) := by
    rw [List.drop_eq_getElem_cons hlen]
    simp only [ChanHe.Preprocessing.entries, List.getElem_map, List.getElem_range, hf]
  simp only [ForestCursor.remaining, hdrop, List.map_cons, Math.output, List.flatMap_cons]

/-- Exact outer charge for one root, including descriptor loading, increment and loop control. -/
theorem ForestCursor.credit_step {a : Arena} {l : Frontend.Layout} {U : ℕ}
    {rs : List (ℕ × ℕ)} (s : ForestCursor) (nodes : List Node) (T : ℕ)
    (hi : s.index < l.count)
    (hf : a.fuel = Cslib.Algorithms.ThreeSum.ChanHe.fuel l.n) :
    s.credit a l U rs T = rootTime a.fuel a.n a.m a.N + 17 +
      ((ChanHe.Preprocessing.entry l U a.fuel rs s.index).task.output
        (Nat.primesLE a.m) a.Λ).length * T +
      (ForestCursor.mk (s.index + 1) nodes).credit a l U rs T := by
  have hr : l.count - s.index = (l.count - (s.index + 1)) + 1 := by omega
  simp only [ForestCursor.credit, s.remaining_step nodes hi hf, List.length_append,
    hr, Nat.add_mul, Nat.one_mul]
  ring

/-- Actual descriptors, live memory and Boolean fold at the native outer loop header. -/
structure ForestCursor.Invariant {r : ℕ} (a : Arena) (w κ n : ℕ)
    (l : Frontend.Layout) (U : ℕ) (rs : List (ℕ × ℕ))
    (s : ForestCursor) (x : Data (registerCount r)) : Prop where
  /-- Every native word remains bounded, including used callee scratch. -/
  bounded : x.Bounded (w + 2)
  /-- Persistent traversal parameters survive every root. -/
  controls : a.Controls (x.comap (preprocessingRegisters r))
  /-- Actual frontend descriptors and compact arrays remain available. -/
  frontend : Frontend.Output l U rs x.mem
  /-- Actual native descriptor base. -/
  descriptors : x.regs (preprocessingRegisters r ChanHe.Preprocessing.descriptors) = l.descriptors
  /-- Actual native root count. -/
  roots : x.regs (preprocessingRegisters r ChanHe.Preprocessing.roots) = l.count
  /-- Actual next descriptor index. -/
  current : x.regs (preprocessingRegisters r ChanHe.Preprocessing.current) = s.index
  /-- Native shared recursion fuel. -/
  levels : x.regs (preprocessingRegisters r ChanHe.Preprocessing.levels) = a.fuel
  /-- Native descriptor stride. -/
  stride : x.regs (preprocessingRegisters r ChanHe.Preprocessing.stride) = 6
  /-- Native outer-loop increment constant. -/
  increment : x.regs (preprocessingRegisters r ChanHe.Preprocessing.one) = 1
  /-- All roots up to this index have been executed. -/
  index_le : s.index ≤ l.count
  /-- Actual prime bitmap remains live. -/
  bitmap : a.Bitmap x.mem
  /-- Heap remains above shared reservations. -/
  floor : a.floor ≤ x.regs (preprocessingRegisters r heap)
  /-- Every remaining root retains its own complete allocation allowance. -/
  heapBudget : x.regs (preprocessingRegisters r heap) + (l.count - s.index) *
    (Math.work a.fuel * allocationSize a.n a.m a.N) ≤ a.ceiling
  /-- Actual common packed length. -/
  packedLength : x.regs (preprocessingRegisters r ChanHe.Preprocessing.packedLength) = 4 * a.N
  /-- Computed caller value envelope. -/
  envelopeValue : x.regs (controllerRegisters r Decision.envelope) =
    (n + 2) ^ envelopeExponent κ
  /-- Native Boolean constant one. -/
  unit : x.regs (controllerRegisters r Decision.one) = 1
  /-- Accumulated result is a raw Boolean. -/
  boolean : x.regs (controllerRegisters r answer) ≤ 1
  /-- Every consumed node contributes exactly its Convolution verdict. -/
  verdict : x.regs (controllerRegisters r answer) = 1 ↔
    ∃ node ∈ s.nodes, Cslib.Algorithms.ThreeSum.Convolution (4 * a.N) (node.oneArray a.U)
  /-- Consumed prefix and untouched roots retain the entire finite forest preorder. -/
  exactOutput : s.nodes ++ s.remaining a l U rs = Math.output (Nat.primesLE a.m) a.Λ
    ((ChanHe.Preprocessing.entries l U rs).map Entry.task)
  /-- Original frontend/source cells survive for every later root. -/
  protectedMemory : ∀ p < a.stack, x.mem p = a.retained p

/-- A live outer header can afford the one complete root it is about to execute. -/
theorem ForestCursor.Invariant.root_budget {r w κ n U : ℕ} {a : Arena}
    {l : Frontend.Layout} {rs : List (ℕ × ℕ)} {s : ForestCursor}
    {x : Data (registerCount r)} (h : s.Invariant a w κ n l U rs x)
    (hc : (Cond.lt (preprocessingRegisters r ChanHe.Preprocessing.current)
      (preprocessingRegisters r ChanHe.Preprocessing.roots)).Holds x) :
    (rootArena a x).ceiling ≤ a.ceiling := by
  have hi : s.index < l.count := by
    simpa only [Cond.holds_lt, h.current, h.roots] using hc
  have hm : 1 ≤ l.count - s.index := by omega
  have hp := Nat.mul_le_mul_left (Math.work a.fuel * allocationSize a.n a.m a.N) hm
  rw [Nat.mul_one, Nat.mul_comm _ (l.count - s.index)] at hp
  have hb := h.heapBudget
  change x.regs (preprocessingRegisters r heap) + Math.work a.fuel *
    allocationSize a.n a.m a.N ≤ a.ceiling
  omega

end Cslib.Algorithms.WordRAM.ThreeSum.Decision.Visitor

end

section

namespace Cslib.Algorithms.WordRAM.ThreeSum.Decision.Visitor

open Cslib.WordRAM
open ChanHe.Traversal
open ChanHe.Preprocessing

private structure Prepared (κ n : ℕ) (rs : List (ℕ × ℕ)) (x : Data 128) : Prop where
  saved : Saved κ n x
  controls : (arena κ n x.mem).Controls x
  bitmap : (arena κ n x.mem).Bitmap x.mem
  heap : x.regs ChanHe.Traversal.heap = (arena κ n x.mem).floor
  frontend : Frontend.Output (Frontend.layout κ n) ((n + 2) ^ κ) rs x.mem

private theorem prepareTraversal_exec {κ n w : ℕ} (rs : List (ℕ × ℕ)) (x : Data 128)
    (hw : ChanHe.Preprocessing.width κ n ≤ w + 2)
    (hfront : Frontend.Output (Frontend.layout κ n) ((n + 2) ^ κ) rs x.mem)
    (hparams : ChanHe.Parameters.Output n ((n + 2) ^ κ) (x.comap Frontend.parameterRegisters))
    (hbase : x.regs Frontend.descriptorBase = (Frontend.layout κ n).descriptors)
    (hcount : x.regs Frontend.descriptorCount = (Frontend.layout κ n).count)
    (hend : x.regs Frontend.heapEnd = (Frontend.layout κ n).endpoint)
    (hcard : rs.length ≤ n) :
    let m := Cslib.Algorithms.ThreeSum.ChanHe.mPar n (2 * (n + 2) ^ κ)
    let F := Cslib.Algorithms.ThreeSum.ChanHe.fuel n
    ∃ y, ExecWithin (w + 2) prepareTraversal x y
        (13 + (2 + ((m + 1) * (7 * m + 15) + 8)) + 19 + (4 * (F + 1) + 5)) ∧
      Prepared κ n rs y := by
  have hfits := setup_fits hw x.mem
  obtain ⟨p, hp, ps, pm⟩ := snapshot_exec x hparams hbase hcount hend hfits.2.2.2
  obtain ⟨q, hq, qs, qm, qcount, qbitmap, qprefix⟩ := primes_exec p ps hfits.2.1
  obtain ⟨r, hr, rsaved, rcontrols, rcount, rpower, rremaining, rscalar, rm⟩ :=
    setupTraversal_exec q qs qcount (setup_fits hw q.mem).1
  obtain ⟨b, hb, bs, bcontrols, bcount, bheap, _, _, bm⟩ :=
    finish_exec r rsaved rcontrols rcount rpower rremaining rscalar
      (setup_fits hw r.mem).2.2.1 ((setup_fits hw r.mem).1.of_le (by omega))
  have bmem : b.mem = q.mem := bm.trans rm
  refine ⟨b, (hp.within.seq (hq.seq (hr.within.seq hb))).mono (by omega),
    bs, ?_, ?_, ?_, ?_⟩
  · simpa only [bmem, rm] using bcontrols
  · exact fun v hv => by
      change b.mem ((Frontend.layout κ n).endpoint + v) = _; rw [bmem]; exact qbitmap v hv
  · simpa only [bmem, rm] using bheap
  · rw [bmem]
    exact hfront.frame hcard fun v hv => (qprefix v hv).trans (congrFun pm v)

/-- Execute every shared preparation instruction and the value-envelope loop before the forest.
Only actual frontend output and the uniform ordinary width are supplied. -/
theorem initialize_forest {r κ n w d : ℕ} (rs : List (ℕ × ℕ))
    (x : Data (registerCount r)) (hw : Decision.width κ d n ≤ w + 2)
    (hx : x.Bounded (w + 2))
    (hlen : x.regs (controllerRegisters r inputLength) = n)
    (hans : x.regs (controllerRegisters r answer) = 0)
    (hfront : Frontend.Output (Frontend.layout κ n) ((n + 2) ^ κ) rs x.mem)
    (hparams : ChanHe.Parameters.Output n ((n + 2) ^ κ)
      ((x.comap (preprocessingRegisters r)).comap Frontend.parameterRegisters))
    (hbase : x.regs (preprocessingRegisters r Frontend.descriptorBase) =
      (Frontend.layout κ n).descriptors)
    (hcount : x.regs (preprocessingRegisters r Frontend.descriptorCount) =
      (Frontend.layout κ n).count)
    (hend : x.regs (preprocessingRegisters r Frontend.heapEnd) =
      (Frontend.layout κ n).endpoint) (hcard : rs.length ≤ n) :
    let m := Cslib.Algorithms.ThreeSum.ChanHe.mPar n (2 * (n + 2) ^ κ)
    let F := Cslib.Algorithms.ThreeSum.ChanHe.fuel n
    ∃ y, ExecWithin (w + 2)
        (.seq (prepareTraversal.rename (preprocessingRegisters r))
          (.seq (prepareEnvelope κ) (Decision.power.rename (controllerRegisters r)))) x y
        (13 + (2 + ((m + 1) * (7 * m + 15) + 8)) + 19 + (4 * (F + 1) + 5) +
          (4 * envelopeExponent κ + 8)) ∧
      (ForestCursor.mk 0 []).Invariant (arena κ n y.mem) w κ n
        (Frontend.layout κ n) ((n + 2) ^ κ) rs y := by
  have hpre := (preprocessing_width_le κ d n).trans hw
  obtain ⟨b, hb, hprep, hframe⟩ := ExecWithin.rename_post (preprocessing_injective r)
    (prepareTraversal_exec rs (x.comap (preprocessingRegisters r)) hpre
      (by simpa only [Data.comap_mem] using hfront) hparams hbase hcount hend hcard)
  have hc (i : Fin 16) : b.regs (controllerRegisters r i) =
      x.regs (controllerRegisters r i) :=
    hframe _ (fun j => (controller_ne_preprocessing i j).symm)
  obtain ⟨y, hy, hyenv, hyone, hyans, hyp, hym⟩ :=
    exec_initializeEnvelope b hw ((hc _).trans hlen)
  have hys := hprep.saved.congr (y := y.comap (preprocessingRegisters r))
    (fun i _ _ => by simpa only [Data.comap_regs] using hyp i)
  obtain ⟨-, hbc, hbb, hbh, hbf⟩ := hprep
  simp only [Data.comap_mem, Data.comap_regs] at hbc hbb hbh hbf
  have yah : y.regs (preprocessingRegisters r ChanHe.Traversal.heap) = (arena κ n y.mem).floor := by
    rw [hyp, hbh, hym]
  have ya : y.regs (controllerRegisters r answer) = 0 := hyans.trans ((hc _).trans hans)
  refine ⟨y, hb.seq hy, {
    bounded := hy.bounded (hb.bounded hx)
    controls := by
      simpa only [hym] using hbc.congr fun i _ => by simpa only [Data.comap_regs] using hyp i
    frontend := by simpa only [hym] using hbf
    descriptors := hys.base
    roots := hys.count
    current := hys.index
    levels := hys.fuel
    stride := hys.stride
    increment := hys.one
    index_le := Nat.zero_le _
    bitmap := by simpa only [hym] using hbb
    floor := yah.ge
    heapBudget := (congrArg (· + _) yah).le
    packedLength := hys.length.trans <| by
      dsimp only [arena]
      ring
    envelopeValue := hyenv
    unit := hyone
    boolean := by omega
    verdict := by simp [ya]
    exactOutput := by simp [ForestCursor.remaining]
    protectedMemory := fun _ _ => rfl }⟩

end Cslib.Algorithms.WordRAM.ThreeSum.Decision.Visitor

end

section

namespace Cslib.Algorithms.WordRAM.ThreeSum.Decision.Visitor

open Cslib.WordRAM
open Cslib.Algorithms.ThreeSum.ChanHe (Node)
open ChanHe.Traversal

/-- Execute the next actual frontend descriptor within its own root allocation allowance. -/
theorem execute_next_root {r κ n w U : ℕ} {a : Arena} {l : Frontend.Layout}
    {input : List ℤ} {rs : List (ℕ × ℕ)} {s : ForestCursor} {x : Data (registerCount r)}
    (c : Host.Callee r) (hw : width κ c.widthCoefficient n ≤ w + 2)
    (ha : a.Separated)
    (hresources : a.ceiling ≤ (n + 2) ^ envelopeExponent κ ∧
      4 * a.N < (n + 2) ^ envelopeExponent κ ∧
      60 * a.U + 40 ≤ (n + 2) ^ envelopeExponent κ)
    (hready : a.Ready w) (h : s.Invariant a w κ n l U rs x)
    (hc : (Cond.lt (preprocessingRegisters r ChanHe.Preprocessing.current)
      (preprocessingRegisters r ChanHe.Preprocessing.roots)).Holds x)
    (hn : a.n = l.n + 1) (hU : a.U = 2 * U) (hfront : l.endpoint ≤ a.stack)
    (hkeys : ∀ k, k ∈ rs.map Prod.fst ↔ k ∈ input.map Signed.encode)
    (hnd : (rs.map Prod.fst).Nodup) (hcard : rs.length ≤ l.n)
    (hvalues : ∀ z ∈ input, |z| ≤ (U : ℤ)) :
    let e := ChanHe.Preprocessing.entry l U a.fuel rs s.index
    let T := Host.callerTime (4 * a.N)
      (c.time (Host.sideLength (4 * a.N)) (2 * (n + 2) ^ envelopeExponent κ + 1)) + 8
    ∃ y, ExecWithin (w + 2)
        (.seq (ChanHe.Preprocessing.loadRoot.rename (preprocessingRegisters r)) (oneRoot c.code))
        x y (14 + rootTime a.fuel a.n a.m a.N +
          (e.task.output (Nat.primesLE a.m) a.Λ).length * T) ∧
      (Cursor.mk [] (s.nodes ++ e.task.output (Nat.primesLE a.m) a.Λ)).Invariant
        (rootArena a x) w κ n (s.nodes ++ e.task.output (Nat.primesLE a.m) a.Λ) y ∧
      (∀ p < a.stack, y.mem p = x.mem p) ∧
      ∀ i : Fin 128, 109 ≤ i.val → i ≠ ChanHe.Preprocessing.address →
        y.regs (preprocessingRegisters r i) = x.regs (preprocessingRegisters r i) := by
  let e := ChanHe.Preprocessing.entry l U a.fuel rs s.index
  let b := rootArena a x
  have hi : s.index < l.count := by
    simpa only [Cond.holds_lt, h.current, h.roots] using hc
  have hceil := h.root_budget hc
  have hheap : x.regs (preprocessingRegisters r heap) ≤ a.ceiling := by
    have := h.heapBudget; omega
  have hstack : a.stack ≤ x.regs (preprocessingRegisters r heap) := by
    have := ha.2.1; have := ha.2.2.1; have := h.floor; omega
  have haddr : l.descriptors + 6 * s.index + 5 ≤ a.ceiling := by
    have hd := l.descriptor_before (ChanHe.Preprocessing.entry_slot hi (2 : Fin 3)) l.arrays
    change l.descriptors + 2 * (3 * s.index + 2) + 2 ≤ l.endpoint at hd
    omega
  have hsum := envelope_ge_sum a.ceiling a.n a.m a.Λ a.U a.N
  have hfit := (Signed.unsigned_fits_of_signed hready.2.2).of_le (haddr.trans (by omega))
  have hload := ChanHe.Preprocessing.loadRoot_exec (x.comap (preprocessingRegisters r))
    ⟨fun i => h.bounded.1 (preprocessingRegisters r i), h.bounded.2⟩ hi h.current
    h.descriptors h.levels h.stride h.increment hfit h.frontend
  obtain ⟨p, hp, ⟨hloaded, hmem, hpr⟩, hpouter⟩ :=
    Exec.rename_post (preprocessing_injective r) hload
  change p.mem = x.mem at hmem
  have pheap : p.regs (preprocessingRegisters r heap) =
      x.regs (preprocessingRegisters r heap) := hpr _ (by decide) (by decide)
  have pm (i : Fin 16) : p.regs (controllerRegisters r i) = x.regs (controllerRegisters r i) :=
    hpouter _ (fun j => (controller_ne_preprocessing i j).symm)
  have hinput : RootInput b w κ n e s.nodes p := by
    refine {
      bounded := hp.bounded h.bounded
      controls := h.controls.of_regs_71_96 fun i hi hi' => hpr i (Or.inr hi) (by
        simp only [ne_eq, Fin.ext_iff, ChanHe.Preprocessing.address]; omega)
      loaded := hloaded
      stored := by rw [hmem]; exact ChanHe.Preprocessing.entry_stored hkeys h.frontend hi
      valid := by
        dsimp only [b, rootArena]; rw [hn, hU]
        exact ChanHe.Preprocessing.entry_valid l U a.fuel s.index hkeys hnd hcard hvalues
      bitmap := by simpa only [b, rootArena, Arena.Bitmap, Data.comap_mem, hmem] using h.bitmap
      around := fun j => Or.inl
        ((ChanHe.Preprocessing.entry_ends l U a.fuel rs hcard hi j).trans hfront)
      ends := fun j => pheap ▸
        (ChanHe.Preprocessing.entry_ends l U a.fuel rs hcard hi j).trans (hfront.trans hstack)
      fuel := rfl
      floor := by simpa only [b, rootArena, pheap] using h.floor
      heapBudget := by dsimp only [b, rootArena, e, ChanHe.Preprocessing.entry]; rw [pheap]
      packedLength := (hpr _ (by decide) (by decide)).trans h.packedLength
      envelopeValue := (pm _).trans h.envelopeValue
      unit := (pm _).trans h.unit
      boolean := (pm _).symm ▸ h.boolean
      verdict := by rw [pm]; exact h.verdict
      protectedMemory := by
        simpa only [b, rootArena, Data.comap_mem, hmem] using h.protectedMemory }
  obtain ⟨y, he, hfinal, hprefix, hregs⟩ := root_exec (a := b) c e s.nodes p hw ha
    (rootArena_resources hceil hresources) (rootArena_ready hready hceil) hinput
  refine ⟨y, (hp.within.seq he).mono ?_, hfinal, fun q hq => (hprefix q hq).trans (congrFun hmem q),
    fun i hi hj => (hregs i hi).trans (hpr i (Or.inr (by omega)) hj)⟩
  dsimp only [rootTime, b, rootArena, e, ChanHe.Preprocessing.entry]
  omega

/-- A real descriptor load, complete root visit and index increment preserve every later root's
allocation allowance. The remaining exact node count pays only actual solver calls. -/
theorem forest_body_exec {r κ n w U : ℕ} {a : Arena} {l : Frontend.Layout}
    {input : List ℤ} {rs : List (ℕ × ℕ)} {s : ForestCursor} {x : Data (registerCount r)}
    (c : Host.Callee r) (hw : width κ c.widthCoefficient n ≤ w + 2)
    (ha : a.Separated)
    (hresources : a.ceiling ≤ (n + 2) ^ envelopeExponent κ ∧
      4 * a.N < (n + 2) ^ envelopeExponent κ ∧
      60 * a.U + 40 ≤ (n + 2) ^ envelopeExponent κ)
    (hready : a.Ready w) (h : s.Invariant a w κ n l U rs x)
    (hc : (Cond.lt (preprocessingRegisters r ChanHe.Preprocessing.current)
      (preprocessingRegisters r ChanHe.Preprocessing.roots)).Holds x)
    (hn : a.n = l.n + 1) (hU : a.U = 2 * U)
    (hf : a.fuel = Cslib.Algorithms.ThreeSum.ChanHe.fuel l.n)
    (hfront : l.endpoint ≤ a.stack)
    (hkeys : ∀ k, k ∈ rs.map Prod.fst ↔ k ∈ input.map Signed.encode)
    (hnd : (rs.map Prod.fst).Nodup) (hcard : rs.length ≤ l.n)
    (hvalues : ∀ z ∈ input, |z| ≤ (U : ℤ)) :
    let T := Host.callerTime (4 * a.N)
      (c.time (Host.sideLength (4 * a.N)) (2 * (n + 2) ^ envelopeExponent κ + 1)) + 8
    ∃ (s' : ForestCursor) (y : Data (registerCount r)) (t : ℕ),
      ExecWithin (w + 2)
        (.seq (ChanHe.Preprocessing.loadRoot.rename (preprocessingRegisters r))
          (.seq (oneRoot c.code) (.op (.bin .add
            (preprocessingRegisters r ChanHe.Preprocessing.current)
            (preprocessingRegisters r ChanHe.Preprocessing.current)
            (preprocessingRegisters r ChanHe.Preprocessing.one))))) x y t ∧
      s'.Invariant a w κ n l U rs y ∧
      t + 2 + s'.credit a l U rs T ≤ s.credit a l U rs T := by
  let e := ChanHe.Preprocessing.entry l U a.fuel rs s.index
  let T := Host.callerTime (4 * a.N)
    (c.time (Host.sideLength (4 * a.N)) (2 * (n + 2) ^ envelopeExponent κ + 1)) + 8
  have hi : s.index < l.count := by
    simpa only [Cond.holds_lt, h.current, h.roots] using hc
  obtain ⟨y, he, hy, hprefix, hregs⟩ :=
    execute_next_root c hw ha hresources hready h hc hn hU hfront hkeys hnd hcard hvalues
  have yi : y.regs (preprocessingRegisters r ChanHe.Preprocessing.current) = s.index :=
    (hregs _ (by decide) (by decide)).trans h.current
  have yo : y.regs (preprocessingRegisters r ChanHe.Preprocessing.one) = 1 :=
    (hregs _ (by decide) (by decide)).trans h.increment
  have hfit : Fits (w + 2) (s.index + 1) :=
    (h.bounded.1 (preprocessingRegisters r ChanHe.Preprocessing.roots)).of_le (by
      rw [h.roots]; omega)
  let current := preprocessingRegisters r ChanHe.Preprocessing.current
  let one := preprocessingRegisters r ChanHe.Preprocessing.one
  let z := y.set current (s.index + 1)
  have hz : Exec (B := .standard) (w + 2) (.op (.bin .add current current one)) y z 1 := by
    simpa only [BinOp.eval, current, one, yi, yo, z] using
      Exec.bin (w := w + 2) (f := .add) (d := current) (i := current) (j := one) (x := y)
        (by simpa only [BinOp.eval, current, one, yi, yo] using hfit)
  have zreg (i : Fin 128) (hi : i ≠ ChanHe.Preprocessing.current) :
      z.regs (preprocessingRegisters r i) = y.regs (preprocessingRegisters r i) := by
    simp only [z, Data.set_regs, Function.update_of_ne (a' := current)
      fun he => hi ((preprocessing_injective r) he)]
  have zouter (i : Fin 128) (hi : 109 ≤ i.val) (hc : i ≠ ChanHe.Preprocessing.current)
      (ha : i ≠ ChanHe.Preprocessing.address) :
      z.regs (preprocessingRegisters r i) = x.regs (preprocessingRegisters r i) :=
    (zreg i hc).trans (hregs i hi ha)
  have zm (i : Fin 16) : z.regs (controllerRegisters r i) = y.regs (controllerRegisters r i) := by
    simp only [z, current, Data.set_regs, Function.update_apply,
      controller_ne_preprocessing, ↓reduceIte]
  have hheap := h.heapBudget
  have hrem : l.count - s.index = (l.count - (s.index + 1)) + 1 := by omega
  rw [hrem, Nat.add_mul, Nat.one_mul] at hheap
  let s' : ForestCursor := ⟨s.index + 1, s.nodes ++ e.task.output (Nat.primesLE a.m) a.Λ⟩
  refine ⟨s', z, rootTime a.fuel a.n a.m a.N + 15 +
    (e.task.output (Nat.primesLE a.m) a.Λ).length * T, ?_, ?_, ?_⟩
  · obtain ⟨_, _, _, hload, hroot, ht⟩ := ExecWithin.seq_iff.mp he
    exact (hload.seq (hroot.seq hz.within)).mono (by dsimp only [e, T] at *; omega)
  · refine {
      bounded := hz.bounded hy.bounded
      controls := hy.controls.of_regs_71_96 (fun i _ hi => zreg i (by
        simp only [ne_eq, Fin.ext_iff, ChanHe.Preprocessing.current]; omega))
      frontend := h.frontend.frame hcard (fun p hp => hprefix p (hp.trans_le hfront))
      descriptors := (zouter _ (by decide) (by decide) (by decide)).trans h.descriptors
      roots := (zouter _ (by decide) (by decide) (by decide)).trans h.roots
      current := rfl
      levels := (zouter _ (by decide) (by decide) (by decide)).trans h.levels
      stride := (zouter _ (by decide) (by decide) (by decide)).trans h.stride
      increment := (zouter _ (by decide) (by decide) (by decide)).trans h.increment
      index_le := by dsimp only [s']; omega
      bitmap := hy.bitmap
      floor := by simpa only [rootArena, zreg heap (by decide)] using hy.floor
      heapBudget := by
        have hh : y.regs (preprocessingRegisters r heap) ≤
            x.regs (preprocessingRegisters r heap) +
              Math.work a.fuel * allocationSize a.n a.m a.N := by
          simpa only [rootArena, Cursor.work, List.map_nil, Math.potential, List.sum_nil,
            Nat.zero_mul, Nat.add_zero] using hy.heapBudget
        change z.regs (preprocessingRegisters r heap) + (l.count - (s.index + 1)) * _ ≤ _
        rw [zreg _ (by decide)]; omega
      packedLength := (zreg _ (by decide)).trans hy.packedLength
      envelopeValue := (zm _).trans hy.envelopeValue
      unit := (zm _).trans hy.unit
      boolean := (zm _).symm ▸ hy.boolean
      verdict := by rw [zm]; exact hy.verdict
      exactOutput := by
        change (s.nodes ++ e.task.output (Nat.primesLE a.m) a.Λ) ++ _ = _
        rw [List.append_assoc, ← s.remaining_step s'.nodes hi hf]; exact h.exactOutput
      protectedMemory := hy.protectedMemory }
  · have hpay := s.credit_step (U := U) (rs := rs) s'.nodes T hi hf
    change s.credit a l U rs T = _ at hpay
    rw [hpay]; dsimp only [e, T, s']; omega

/-- Execute the entire actual descriptor loop with exact mathematical output and Boolean fold.
The final loop test and every native descriptor increment are included in the charge. -/
theorem forest_exec {r κ n w U : ℕ} {a : Arena} {l : Frontend.Layout}
    {input : List ℤ} {rs : List (ℕ × ℕ)} {s : ForestCursor} {x : Data (registerCount r)}
    (c : Host.Callee r) (hw : width κ c.widthCoefficient n ≤ w + 2)
    (ha : a.Separated)
    (hresources : a.ceiling ≤ (n + 2) ^ envelopeExponent κ ∧
      4 * a.N < (n + 2) ^ envelopeExponent κ ∧
      60 * a.U + 40 ≤ (n + 2) ^ envelopeExponent κ)
    (hready : a.Ready w) (h : s.Invariant a w κ n l U rs x)
    (hn : a.n = l.n + 1) (hU : a.U = 2 * U)
    (hf : a.fuel = Cslib.Algorithms.ThreeSum.ChanHe.fuel l.n)
    (hfront : l.endpoint ≤ a.stack)
    (hkeys : ∀ k, k ∈ rs.map Prod.fst ↔ k ∈ input.map Signed.encode)
    (hnd : (rs.map Prod.fst).Nodup) (hcard : rs.length ≤ l.n)
    (hvalues : ∀ z ∈ input, |z| ≤ (U : ℤ)) :
    let T := Host.callerTime (4 * a.N)
      (c.time (Host.sideLength (4 * a.N)) (2 * (n + 2) ^ envelopeExponent κ + 1)) + 8
    ∃ (s' : ForestCursor) (y : Data (registerCount r)),
      ExecWithin (w + 2) (forest c.code) x y (s.credit a l U rs T + 2) ∧
      s'.Invariant a w κ n l U rs y ∧ s'.index = l.count ∧
      s'.nodes = Math.output (Nat.primesLE a.m) a.Λ
        ((ChanHe.Preprocessing.entries l U rs).map Entry.task) := by
  let T := Host.callerTime (4 * a.N)
    (c.time (Host.sideLength (4 * a.N)) (2 * (n + 2) ^ envelopeExponent κ + 1)) + 8
  obtain ⟨s', y, he, hy, hc⟩ := ExecWithin.loop_potential_state
    (fun (s : ForestCursor) y => s.Invariant a w κ n l U rs y)
    (fun s => s.credit a l U rs T)
    (fun s x hi hc => forest_body_exec c hw ha hresources hready hi hc
      hn hU hf hfront hkeys hnd hcard hvalues) h
  have hend : s'.index = l.count := hy.index_le.antisymm (by
    simpa only [Cond.holds_lt, hy.current, hy.roots, not_lt] using hc)
  refine ⟨s', y, he, hy, hend, ?_⟩
  have hlen : (ChanHe.Preprocessing.entries l U rs).length = l.count := by
    simp only [ChanHe.Preprocessing.entries, List.length_map, List.length_range]
  simpa only [ForestCursor.remaining, hend, ← hlen, List.drop_length, List.map_nil,
    Math.output, List.flatMap_nil, List.append_nil] using hy.exactOutput

end Cslib.Algorithms.WordRAM.ThreeSum.Decision.Visitor

end
